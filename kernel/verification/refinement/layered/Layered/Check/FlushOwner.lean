import Layered.Check.FlushFrames
import Layered.Check.PooledNameRows

/-! # The owner's state across worker dispatch and settlement -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.EndStatement
open Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- What the owner can still read after its terms and environment have been frozen,
forked for workers, and retired. The backing storage may change. -/
structure FlushOwnerFrame (a b : parse.Input) (rows : U32 → Option env.Decl) (ownerCtx : synthetic.Context) : Prop where
  views : b.views = a.views
  transaction : b.transaction = a.transaction
  context : b.context = a.context
  generations : b.generations = a.generations
  checks : b.package_verdicts = a.package_verdicts
  store : StoreOK b.t.u.levels b.t.scope
  levelsWF : LevelArenaWF b.t.u.levels
  inst : InstOK b.t
  nodes : ∀ k, termCell b.t.scope k = termCell a.t.scope k
  levels : ∀ k, arenaCell b.t.u.levels k = arenaCell a.t.u.levels k
  decls : b.env.decls = a.env.decls
  nameMap : b.env.name_map = a.env.name_map
  nameIntern : b.env.name_intern = a.env.name_intern
  cache : b.env.checking_cache = a.env.checking_cache
  names : ∀ k, arenaCell b.env.names k = arenaCell a.env.names k
  keys : ∀ k, arenaCell b.env.name_keys k = arenaCell a.env.name_keys k
  tables : FlushNameTablesOK b.env
  envOK : EnvOK b.t b.env ownerCtx rows

theorem FlushOwnerFrame.trans {a b c rows ownerCtx}
    (h : FlushOwnerFrame a b rows ownerCtx) (j : FlushOwnerFrame b c rows ownerCtx) : FlushOwnerFrame a c rows ownerCtx :=
  ⟨j.views.trans h.views, j.transaction.trans h.transaction, j.context.trans h.context,
    j.generations.trans h.generations, j.checks.trans h.checks, j.store, j.levelsWF, j.inst,
    fun k => (j.nodes k).trans (h.nodes k), fun k => (j.levels k).trans (h.levels k), j.decls.trans h.decls, j.nameMap.trans h.nameMap,
    j.nameIntern.trans h.nameIntern, j.cache.trans h.cache, fun k => (j.names k).trans (h.names k),
    fun k => (j.keys k).trans (h.keys k), j.tables, j.envOK⟩
theorem FlushOwnerFrame.reader {a b rows ownerCtx} (frame : FlushOwnerFrame a b rows ownerCtx) {ctx}
    (start : EnvOK a.t a.env ctx rows) (levels : LevelArenaWF a.t.u.levels) : EnvOK b.t b.env ctx rows := by
  have length {α : Type} [Leap.EndStatement.ArenaRecord α] {x y : verified_arena.Arena α} (wx : ArenaWF x) (wy : ArenaWF y)
      (cells : ∀ k, arenaCell y k = arenaCell x k) : arenaLen y = arenaLen x :=
    Nat.le_antisymm (arenaLen_le_of_extends wy wx (arenaExtends_of_cells (fun k => (cells k).symm)))
      (arenaLen_le_of_extends wx wy (arenaExtends_of_cells cells))
  exact envOK_of_cells_eq start frame.decls frame.nameMap frame.cache frame.envOK.namesWF
    (length start.namesWF frame.envOK.namesWF frame.names) frame.names frame.nodes
    (length levels.mem frame.levelsWF.mem frame.levels)

/-- A store left in the pool during flush has only the captured reader after drainage.
Its actual verdicts retain their key while the owner freezes and retires its arenas. -/
theorem FlushOwnerFrame.pool_entry {a b : parse.Input} {rows s ownerCtx} (frame : FlushOwnerFrame a b rows ownerCtx)
    (levelsWF : LevelArenaWF a.t.u.levels)
    (gen : b.generations = a.generations) (ctx : b.context = a.context) (jobs : b.jobs.val = [])
    (entry : StorePoolEntryOK a rows s) : StorePoolEntryOK b rows s := by
  sorry

private theorem settle_owner_frame
    {a b : parse.Input} {dispatched : alloc.vec.Vec parse.Dispatched} {batch : parse.Batch}
    {rows : U32 → Option env.Decl} {ownerCtx : synthetic.Context}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env ownerCtx rows)
    (run : a.settle_batch dispatched batch = Result.ok (.Ok (), b)) : FlushOwnerFrame a b rows ownerCtx := by
  sorry

/-- A successful flush drains the queues and preserves the owner's readable cells,
including when it dispatches jobs and settles the observed worker handles. -/
theorem flush_owner_frame
    (hPool : ∀ (checkers : parse.checkers.Checkers) (work : parse.Work) (h : parse.checkers.Handle _) res,
      parse.checkers.Checkers.run checkers work = Result.ok (.Ok h) →
      parse.checkers.Handle.wait h = Result.ok (.Ok res) →
      ∃ b, parse.Work.run work = Result.ok (res, b))
    (hArcGetMut : ∀ {α : Type} [Leap.EndStatement.ArenaRecord α] (x : storage.Base α) (o : Option (storage.Base α))
      (back : Option (storage.Base α) → storage.Base α),
      alloc.sync.Arc.get_mut alloc.alloc.Global x = Result.ok (o, back) →
      (o = none ∧ back none = x) ∨ (o = some x ∧ ∀ y, back (some y) = y))
    {a b : parse.Input} {rows : U32 → Option env.Decl} {ownerCtx : synthetic.Context}
    (hs : StoreOK a.t.u.levels a.t.scope) (hl : LevelArenaWF a.t.u.levels) (hi : InstOK a.t)
    (ht : FlushNameTablesOK a.env) (he : EnvOK a.t a.env ownerCtx rows)
    (run : a.flush = Result.ok (.Ok (), b)) :
    a.transaction_failed = false ∧ b.transaction_failed = false ∧ b.jobs.val = [] ∧
    FlushOwnerFrame a b rows ownerCtx := by
  sorry

end Layered.Check
