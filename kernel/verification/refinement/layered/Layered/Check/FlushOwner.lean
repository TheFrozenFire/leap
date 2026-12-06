import Layered.Check.FlushFrames

/-! # The owner's state across worker dispatch and settlement -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.EndStatement
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- What the owner can still read after its terms and environment have been frozen,
forked for workers, and retired. The backing storage may change. -/
structure FlushOwnerFrame (a b : parse.Input) (rows : U32 → Option env.Decl) : Prop where
  views : b.views = a.views
  transaction : b.transaction = a.transaction
  context : b.context = a.context
  generations : b.generations = a.generations
  checks : b.checks = a.checks
  store : StoreOK b.t.u.levels b.t.scope
  levelsWF : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, arenaCell b.t.scope.nodes k = arenaCell a.t.scope.nodes k
  metaCells : ∀ k, arenaCell b.t.scope.«meta» k = arenaCell a.t.scope.«meta» k
  levels : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  decls : b.env.decls = a.env.decls
  nameMap : b.env.name_map = a.env.name_map
  nameIntern : b.env.name_intern = a.env.name_intern
  cache : b.env.checking_cache = a.env.checking_cache
  names : ∀ k, arenaCell b.env.names k = arenaCell a.env.names k
  keys : ∀ k, arenaCell b.env.name_keys k = arenaCell a.env.name_keys k
  tables : FlushNameTablesOK b.env
  envOK : EnvOK b.t b.env b.context rows

theorem FlushOwnerFrame.trans {a b c rows}
    (h : FlushOwnerFrame a b rows) (j : FlushOwnerFrame b c rows) : FlushOwnerFrame a c rows :=
  ⟨j.views.trans h.views, j.transaction.trans h.transaction, j.context.trans h.context,
    j.generations.trans h.generations, j.checks.trans h.checks, j.store, j.levelsWF, j.inst,
    fun k => (j.nodes k).trans (h.nodes k), fun k => (j.metaCells k).trans (h.metaCells k),
    fun k => (j.levels k).trans (h.levels k), j.decls.trans h.decls, j.nameMap.trans h.nameMap,
    j.nameIntern.trans h.nameIntern, j.cache.trans h.cache, fun k => (j.names k).trans (h.names k),
    fun k => (j.keys k).trans (h.keys k), j.tables, j.envOK⟩

private theorem finish_owner_frame
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {rows : U32 → Option env.Decl}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env a.context rows)
    (run : a.finish = Result.ok (.Ok (), b)) : FlushOwnerFrame a b rows := by
  obtain ⟨-, -, -, views, transaction, -, ctx, gen, checks, store, lw, inst, -, -, nodes, metaCells,
    levels, decls, nameMap, nameIntern, cache, names, keys, tables, envOK, -⟩ :=
    finish_framing hMapErrOk hs hl hi ht he run
  exact ⟨views, transaction, ctx, gen, checks, store, lw, inst, nodes, metaCells, levels, decls,
    nameMap, nameIntern, cache, names, keys, tables, ctx ▸ envOK⟩

/-- A successful flush drains the queues and preserves the owner's readable cells,
including when it dispatches jobs and settles the observed worker handles. -/
theorem flush_owner_frame
    (hPool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool))
      (f : F) (h : parse.checkers.Handle T) (res : T),
      parse.checkers.run inst f = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, inst.call_once f () = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    (hMapErrOk : ∀ r t t',
      core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
        Result.ok (.Ok (), t') → r = .Ok () ∧ t' = t)
    {a b : parse.Input} {rows : U32 → Option env.Decl}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env a.context rows)
    (run : a.flush = Result.ok (.Ok (), b)) :
    a.transaction_failed = false ∧ b.transaction_failed = false ∧ b.jobs.val = [] ∧
    b.pending.val = [] ∧ b.pending_batch = none ∧ FlushOwnerFrame a b rows := by
  obtain ⟨start, done_, jobs, pending, batch, -, -, -, first, second, before, dispatch, after⟩ :=
    flush_ok (fun r t t' eq => (hMapErrOk r t t' eq).1) run
  have f := finish_owner_frame hMapErrOk hs hl hi ht he before
  refine ⟨start, done_, jobs, pending, batch, ?_⟩
  rcases dispatch with ⟨-, rfl⟩ | ⟨-, budget, -, submit⟩
  · exact f.trans (finish_owner_frame hMapErrOk f.store f.levelsWF f.inst f.tables f.envOK after)
  · obtain ⟨_, _, -, -, -, -, -, -, -, -, decls, nameMap, nameIntern, cache, names, keys, tables,
      envOK, views, transaction, -, ctx, gen, checks, -, -, -, -, -, -, -, -, -, -,
      store, lw, inst, nodes, metaCells, levels, -, -⟩ :=
      submit_jobs_ok (inp := { first with transaction_failed := true })
        (inp' := { second with transaction_failed := true }) hPool hArcGetMut
        (fun _ => True) (fun _ _ _ _ => trivial) (fun _ _ => trivial)
        f.store f.levelsWF f.inst f.tables submit
    have mid : FlushOwnerFrame first second rows :=
      ⟨views, transaction, ctx, gen, checks, store, lw, inst, nodes, metaCells, levels, decls,
        nameMap, nameIntern, cache, names, keys, tables, by
          rw [show second.context = first.context from ctx]
          exact envOK _ _ f.envOK⟩
    exact (f.trans mid).trans (finish_owner_frame hMapErrOk mid.store mid.levelsWF mid.inst
      mid.tables mid.envOK after)

end Layered.Check
