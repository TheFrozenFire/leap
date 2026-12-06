import Layered.Check.BuiltinsValidateFrame
import Layered.Check.PoolRelease
import Layered.Check.PoolReaders
import Layered.Check.Transaction
import Layered.Check.EnvOKSteps
import Layered.Session.Reach
import Layered.Check.GenerateInner
import Layered.Check.FlushFrames

/-! Store selection for the pending batch saved across the worker join loop. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.EndStatement Layered.Nbe Layered.Nbe.Physical
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms
namespace Layered.Check

/-- A returned worker store comes from the waited handle of this dispatch. -/
def WorkerReturns (d : parse.Dispatched) (s : nbe.Store) : Prop :=
  ∃ result received failure lr lost covered,
    parse.checkers.Handle.wait d.handle = Result.ok result ∧ core.result.Result.ok result = Result.ok received ∧
    parse.settle_worker_outcome received = Result.ok (failure, some s, lr, lost, covered)

/-- A store pushed by the join loop is the store of the outcome returned by this handle. -/
theorem WorkerReturns.waited {d s} (returned : WorkerReturns d s) :
    ∃ r lr panic covered, parse.checkers.Handle.wait d.handle = Result.ok (.Ok (r, s, lr, panic, covered)) := by
  obtain ⟨received, value, failure, lr, lost, covered, wait, get, settle⟩ := returned
  cases received with
  | Err err =>
    cases Result.ok_injective get
    unfold parse.settle_worker_outcome at settle
    obtain ⟨_, _, settle⟩ := bind_eq_ok settle
    cases Result.ok_injective settle
  | Ok worker =>
    cases Result.ok_injective get
    obtain ⟨r, st, large, panic, ran⟩ := worker
    unfold parse.settle_worker_outcome at settle
    simp only [Aeneas.Std.uncurry_apply_pair] at settle
    obtain ⟨_, _, settle⟩ := bind_eq_ok settle
    have eq := Result.ok_injective settle
    simp only [Prod.mk.injEq, Option.some.injEq] at eq
    obtain ⟨_, rfl, _, _, _⟩ := eq
    exact ⟨_, _, _, _, wait⟩

/-- The saved batch remains a local parameter throughout settlement. The only stores added to the pool come from handles in this iteration. -/
theorem settle_pool (P : nbe.Store → Prop) (batch : Option parse.PendingBatch) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (t : term.Terms)
      (b : Bool) (v : alloc.vec.Vec nbe.Store) (seen : alloc.vec.Vec Bool)
      (earliest panic1 : Option (Usize × error_ast.Error error.Diagnostic))
      (t' : term.Terms) (b' : Bool) (v' : alloc.vec.Vec nbe.Store) (seen' : alloc.vec.Vec Bool)
      (earliest' panic' : Option (Usize × error_ast.Error error.Diagnostic)),
      (∀ s ∈ v.val, P s) → (∀ d ∈ iter.val, ∀ s, WorkerReturns d s → P s) →
      parse.Input.settle_batch_loop iter t b v batch seen earliest panic1 = Result.ok (t', b', v', seen', earliest', panic') →
      ∀ s ∈ v'.val, P s := by
  partial_induct parse.Input.settle_batch_loop
  intro loop ih iter t b v seen earliest panic1 t' b' v' seen' earliest' panic' pool worker h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, listEq⟩
  · obtain ⟨-, -, rfl, -, -, -⟩ := (by simpa only [Prod.mk.injEq] using Result.ok_injective h)
    exact pool
  · obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybeStore, lr, lost, covered⟩, hout, h⟩ := bind_eq_ok h
    obtain ⟨v1, hv, h⟩ := bind_eq_ok h
    have pool1 : ∀ s ∈ v1.val, P s := by
      cases maybeStore with
      | none => cases Result.ok_injective hv; exact pool
      | some st =>
        rw [vec_push_val hv]
        intro s hs
        rcases List.mem_append.mp hs with before | last
        · exact pool s before
        · obtain rfl := List.mem_singleton.mp last
          exact worker d (listEq ▸ List.mem_cons_self) _ ⟨res, received, failure, lr, lost, covered, hr, hrec, hout⟩
    obtain ⟨⟨earliest1, panic2⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, alloc.vec.Vec.deref_mut, Aeneas.Std.uncurry_apply_pair, bind_ok] at h
    obtain ⟨⟨b1, s3⟩, _, h⟩ := bind_eq_ok h
    simp only [Aeneas.Std.uncurry_apply_pair] at h
    cases b1 with
    | false => simp [massert] at h
    | true =>
      simp only [massert, ↓reduceIte, bind_ok] at h
      exact ih iter1 t1 _ v1 { slice := s3 } earliest1 panic2 t' b' v' seen' earliest' panic'
        pool1 (fun d' hd => worker d' (listEq ▸ List.mem_cons_of_mem _ hd)) h


/-- A spawn failure joins the handles already launched and appends their returned stores. -/
theorem abandoned_pool (P : nbe.Store → Prop) :
    ∀ (iter : alloc.vec.into_iter.IntoIter parse.Dispatched) (a b : parse.Input),
      (∀ s ∈ a.stores.val, P s) → (∀ d ∈ iter.val, ∀ s, WorkerReturns d s → P s) →
      parse.Input.join_abandoned_loop iter a = Result.ok b → ∀ s ∈ b.stores.val, P s := by
  partial_induct parse.Input.join_abandoned_loop
  intro loop ih iter a b pool worker h
  obtain ⟨⟨o, iter1⟩, hnext, h⟩ := bind_eq_ok h
  rcases intoIter_next_cases hnext with ⟨rfl, -⟩ | ⟨d, rfl, listEq⟩
  · cases Result.ok_injective h; exact pool
  · obtain ⟨res, hr, h⟩ := bind_eq_ok h
    obtain ⟨received, hrec, h⟩ := bind_eq_ok h
    obtain ⟨t1, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨failure, maybeStore, lr, lost, covered⟩, hout, h⟩ := bind_eq_ok h
    have tail := fun d' (hd : d' ∈ iter1.val) => worker d' (listEq ▸ List.mem_cons_of_mem _ hd)
    cases maybeStore with
    | none => exact ih iter1 { a with t := t1, large_checking_release := a.large_checking_release || lr } b pool tail h
    | some st =>
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      apply ih iter1 { a with t := t1, large_checking_release := a.large_checking_release || lr, stores := v } b _ tail h
      change ∀ s ∈ v.val, P s
      rw [vec_push_val hv]
      intro s hs
      rcases List.mem_append.mp hs with before | last
      · exact pool s before
      · obtain rfl := List.mem_singleton.mp last
        exact worker d (listEq ▸ List.mem_cons_self) _ ⟨res, received, failure, lr, lost, covered, hr, hrec, hout⟩

/-- A holder at the actual reader and fork supplies the native premise even when the generation mismatches. -/
theorem select_in_reader {t : term.Terms} {reader : env.Environment} {ctx : synthetic.Context} {s out : nbe.Store}
    {G : Ghost} (known : KnownResolutions reader ctx ctx.known)
    (holder : HolderOK t reader s.verdict_known s.native)
    (values : (s.generation = none ∨ s.generation = some ctx.generation) →
      ∃ vs, StoreInv (staticWorld t reader ctx ctx.known) G { s with native := vs } reader)
    (locals : (s.generation = none ∨ s.generation = some ctx.generation) → ∀ lid, G.locals s.context.val lid = none)
    (call : nbe.Store.for_context s ctx = Result.ok out) :
    ∃ G', StoreInv (staticWorld t reader ctx ctx.known) G' out reader ∧ ∀ lid, G'.locals out.context.val lid = none := by
  have keyed : synthetic.Context.impl.known ctx = Result.ok s.verdict_known →
      NativeOK (staticWorld t reader ctx ctx.known) ⟨s, reader⟩ := by
    intro hk
    unfold synthetic.Context.impl.known at hk
    obtain ⟨_, _, hk⟩ := bind_eq_ok hk
    exact VerdictsOK.nativeOK_static (holder ctx (by rw [← Result.ok_injective hk]; exact known.headsAt))
  obtain ⟨G', inv, _, keep, reset⟩ := store_for_context_inv values keyed call
  refine ⟨G', inv, ?_⟩
  by_cases retained : s.generation = none ∨ s.generation = some ctx.generation
  · obtain ⟨rfl, eqCtx⟩ := keep retained
    rw [eqCtx]; exact locals retained
  · cases hg : s.generation with
    | none => exact (retained (.inl hg)).elim
    | some gen =>
      have diff : gen ≠ ctx.generation := fun h => retained (.inr (h ▸ hg))
      rw [(reset gen hg diff).1]
      exact fun _ => rfl


/-- A dead job context sees the same checking world on the actual frozen fork. -/
theorem reader_at_fork {parent frozen child remaining : term.Terms} {lease : term.TermsLease}
    {ev : env.Environment} {ctx : synthetic.Context} {rows : U32 → Option env.Decl} {s : nbe.Store}
    {G : Ghost} {key : nbe.Known} {native : NativeVerdicts} (arc : ArcGetMutLaw) (live : ctx.live = false)
    (wf : StoreOK parent.u.levels parent.scope) (levels : LevelArenaWF parent.u.levels)
    (inst : InstOK parent) (envOK : EnvOK parent ev ctx rows)
    (freeze : term.Terms.freeze parent = Result.ok frozen)
    (fork : term.Terms.fork_leased frozen = Result.ok ((child, lease), remaining))
    (pool : StoreInv (staticWorld parent ev ctx ctx.known) G s ev)
    (receipt : HolderOK parent ev key native) :
    StoreInv (staticWorld child ev ctx ctx.known) G s ev ∧ HolderOK child ev key native := by
  obtain ⟨wfF, levelsF, instF, nodesF, _, cellsF, _⟩ := terms_freeze_ok wf levels inst (fun x o back hx => arc x o back hx) freeze
  obtain ⟨_, levelsC, _, _, _, _, nodesC, _, cellsC, _⟩ := terms_fork_leased_ok wfF levelsF instF fork
  have nodes := fun k => (nodesC k).trans (nodesF k)
  have cells := fun k => (cellsC k).trans (cellsF k)
  have hn := arenaExtends_of_cells nodes
  have hl := arenaExtends_of_cells cells
  have same := staticWorld_congr_env_cells (kn := ctx.known) live envOK (envOK.grow hn levels.mem levelsC.mem hl)
    nodes cells (fun _ => rfl) (fun _ => rfl)
  exact ⟨by rw [same]; exact pool, receipt.grow hn hl (.refl _) (.refl _) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩)⟩


/-- An empty recheck, including a prefix in which every slot was seen, returns the popped store unchanged. -/
theorem recheck_no_jobs (state : parse.RecheckState) (before : Usize) (base : Usize × Usize)
    (seen : ∀ idx b, idx.val < before.val → Slice.index_usize state.seen idx = Result.ok b → b = true) :
    ∀ t s pb progress idx result out pg,
      parse.recheck_run_loop state t s pb before base progress idx = Result.ok (result, out, pg) →
      result = none ∧ out = s ∧ pg = progress := by
  partial_induct parse.recheck_run_loop
  intro loop ih t s pb progress idx result out pg run
  dsimp only at run
  split at run
  · rename_i lt
    obtain ⟨b, hb, run⟩ := bind_eq_ok run
    have eq := seen idx b lt hb
    subst b
    simpa only [↓reduceIte, bind_ok, lift, Aeneas.Std.uncurry_apply_pair] using
      ih t s pb progress (idx.wrapping_add 1#usize) result out pg (by simpa only [↓reduceIte, bind_ok, lift, Aeneas.Std.uncurry_apply_pair] using run)
  · obtain ⟨e, e', e''⟩ := (by simpa only [Prod.mk.injEq] using Result.ok_injective run)
    exact ⟨e.symm, e'.symm, e''.symm⟩

/-- On the session alphabet the base map has no entries, so an unselected seed satisfies the fresh alternative of the signed pool predicate. -/
theorem seed_pool_fresh {base copy : NativeVerdicts} {key : nbe.Known} {s : nbe.Store}
    (empty : ∀ m yes, (m, yes) ∉ base.contents.entries)
    (clone : std.collections.hash.map.HashMap.Insts.CoreCloneClone.clone core.clone.CloneU32 core.clone.CloneBool
      rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal base = Result.ok copy)
    (seed : nbe.Store.with_verdicts key copy = Result.ok s) :
    s.generation = none ∧ ∀ W ev, StoreInv W Ghost.init s ev ∧ ∀ lid, Ghost.init.locals s.context.val lid = none := by
  obtain ⟨v, hclone, same, _⟩ := Leap.Refinement.Models.hashMap_clone_spec core.clone.CloneU32 core.clone.CloneBool
    rustc_hash.FxBuildHasher.Insts.CoreCloneClone core.clone.CloneGlobal (fun _ => rfl) (fun _ => rfl) base
  cases Result.ok_injective (hclone.symm.trans clone)
  unfold nbe.Store.with_verdicts at seed
  obtain ⟨fresh, hdef, seed⟩ := bind_eq_ok seed
  cases Result.ok_injective seed
  refine ⟨(store_default_spec hdef).2.2.2, fun W ev => ?_⟩
  have inv := (store_default_inv (W := W) (env := ev) hdef).1
  refine ⟨inv.transport (hnat := ?_) (by cases inv.clearable; constructor <;> assumption)
    (fun _ _ h => h) rfl rfl (fun _ _ h => h) inv.cache.scopes inv.scopesValid inv.scopesBound inv.lastScopeValid, fun _ => rfl⟩
  intro m yes hm
  exact (empty m yes (same ▸ hm)).elim


/-- A local assertion on every store available to a particular detached batch. -/
def SavedStore (t : term.Terms) (pb : parse.PendingBatch) (s : nbe.Store) : Prop :=
  HolderOK t pb.env s.verdict_known s.native ∧
  ∀ job ∈ pb.jobs.val, s.generation = none ∨ s.generation = some job.context.generation →
    ∃ G vs, StoreInv (staticWorld t pb.env job.context job.context.known) G { s with native := vs } pb.env ∧
      ∀ lid, G.locals s.context.val lid = none

/-- The detached batch's key receipt and the fresh store's value invariant suffice
even when an empty recheck puts a seed with a populated map back in the pool. -/
theorem saved_store_of_fresh {t : term.Terms} {pb : parse.PendingBatch} {s : nbe.Store}
    (receipt : HolderOK t pb.env s.verdict_known s.native)
    (values : ∀ W reader, ∃ vs : NativeVerdicts, StoreInv W Ghost.init { s with native := vs } reader) :
    SavedStore t pb s := by
  refine ⟨receipt, fun job _ _ => ?_⟩
  obtain ⟨vs, inv⟩ := values (staticWorld t pb.env job.context job.context.known) pb.env
  exact ⟨Ghost.init, vs, inv, fun _ => rfl⟩

/-- Refusal and caught panic both return a default store. It is valid at every job of the saved batch. -/
theorem saved_store_of_default {t pb s} (fresh : nbe.Store.Insts.CoreDefaultDefault.default = Result.ok s) :
    SavedStore t pb s := by
  refine ⟨fun ctx heads n member => ?_, fun job _ _ => ⟨Ghost.init, s.native, (store_default_inv fresh).1, fun _ => rfl⟩⟩
  rw [(store_default_spec fresh).2.2.1] at member
  cases member

theorem refused_worker_saved_store {R : Type} (rangesInst : parse.Ranges R)
    (catchWorker : ∀ {S O A F : Type} (inst : core.ops.function.FnOnce F (S × O) (A × O))
      (s : S) (o o' : O) (f : F) (a : A),
      parse.catch_worker inst s o f = Result.ok (.Ok a, o') → inst.call_once f (s, o) = Result.ok (a, o'))
    {fork reader initial returned holderTerms pb order jobs ranges budget err lr panic covered flag}
    (call : parse.worker_entry rangesInst fork reader initial jobs order ranges budget =
      Result.ok ((.Err err, returned, lr, panic, covered), flag)) :
    SavedStore holderTerms pb returned := by
  exact saved_store_of_default (worker_entry_ok rangesInst catchWorker (fun _ _ => True) trivial
    (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) call).1

private theorem extends_of_prefix {α : Type} {a b : verified_arena.Arena α}
    (wa : InMemoryArenaWF a) (wb : InMemoryArenaWF b) (pre : arenaVals a <+: arenaVals b) :
    ArenaExtends a b := by
  intro k v cell
  rw [arenaCell_eq_vals wa] at cell
  obtain ⟨suffix, eq⟩ := pre
  rw [arenaCell_eq_vals wb, ← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp cell).1]
  exact cell

private theorem init_verdict_known {s out : nbe.Store} (h : nbe.Store.init s = Result.ok out) :
    out.verdict_known = s.verdict_known := by
  unfold nbe.Store.init at h
  iterate 7 obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  rfl

private theorem clear_verdict_known {s out : nbe.Store} (h : nbe.Store.clear s = Result.ok out) :
    out.verdict_known = s.verdict_known := by
  unfold nbe.Store.clear at h
  iterate 45 obtain ⟨_, _, h⟩ := bind_eq_ok h
  iterate 6 (obtain ⟨⟨_, _⟩, _, h⟩ := bind_eq_ok h; obtain ⟨_, _, h⟩ := bind_eq_ok h)
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  rcases hs : s.last_scope with ⟨_, _, _, _⟩
  rw [hs] at h
  have key := init_verdict_known h
  exact key

/-- After a successful job the store can be read by the jobs with the same captured context. -/
theorem saved_store_of_tag {t : term.Terms} {pb : parse.PendingBatch} {s : nbe.Store} {tag : synthetic.Context} {G : Ghost}
    (gen : s.generation = some tag.generation)
    (unique : ∀ j ∈ pb.jobs.val, j.context.generation = tag.generation → j.context = tag)
    (receipt : HolderOK t pb.env s.verdict_known s.native)
    (inv : StoreInv (staticWorld t pb.env tag tag.known) G s pb.env)
    (empty : ∀ lid, G.locals s.context.val lid = none) : SavedStore t pb s := by
  refine ⟨receipt, fun job member selects => ?_⟩
  rw [gen] at selects
  rcases selects with impossible | matchGen
  · cases impossible
  · rw [unique job member (Option.some.inj matchGen).symm]
    exact ⟨G, s.native, inv, empty⟩

/-- The worker returns its tagged store to the batch's original reader. A trim clears
the term-dependent caches. A retained store reads the same cells at the worker checkpoint. -/
theorem worker_store_at_base {parent child : term.Terms} {reader : env.Environment}
    {tag : synthetic.Context} {G : Ghost} {rows} {s out : nbe.Store}
    (store : StoreOK parent.u.levels parent.scope) (levels : LevelArenaWF parent.u.levels)
    (envOK : EnvOK parent reader tag rows) (dead : tag.live = false)
    (childLevels : LevelArenaWF child.u.levels)
    (nodes : ArenaExtends parent.scope.nodes child.scope.nodes) (univs : ArenaExtends parent.u.levels child.u.levels)
    (gen : s.generation = some tag.generation) (key : s.verdict_known = tag.known)
    (known : KnownResolutions reader tag tag.known) (receipts : HolderOK child reader s.verdict_known s.native)
    (inv : StoreInv (staticWorld child reader tag tag.known) G s reader)
    (empty : ∀ lid, G.locals s.context.val lid = none)
    (finish : (out = s ∧ (∀ k, arenaCell child.scope.nodes k = arenaCell parent.scope.nodes k) ∧
        ∀ k, arenaCell child.u.levels k = arenaCell parent.u.levels k) ∨
      nbe.Store.release_values s = Result.ok out ∨ nbe.Store.clear s = Result.ok out) :
    out.generation = some tag.generation ∧ out.verdict_known = tag.known ∧
    HolderOK parent reader out.verdict_known out.native ∧
    ∃ G', StoreInv (staticWorld parent reader tag tag.known) G' out reader ∧
      ∀ lid, G'.locals out.context.val lid = none := by
  have valid := receipts tag (key ▸ known.headsAt)
  have old : VerdictsOK parent reader tag s.native := fun n hn =>
    .shrink store levels envOK nodes univs (valid n hn)
  rcases finish with ⟨rfl, nc, lc⟩ | trim
  · have eq := staticWorld_congr_env_cells (kn := tag.known) dead envOK
      (envOK.grow nodes levels.mem childLevels.mem univs) nc lc (fun _ => rfl) (fun _ => rfl)
    exact ⟨gen, key, key ▸ old.holder known, G, eq ▸ inv, empty⟩
  have post : StoreInv (staticWorld parent reader tag tag.known) Ghost.init out reader ∧
      out.native = s.native ∧ out.generation = s.generation ∧ out.verdict_known = s.verdict_known := by
    rcases trim with release | clear
    · obtain ⟨h, _, _, nat, g⟩ := store_release_values_restrict_arenas store levels envOK nodes univs inv release
      exact ⟨h, nat, g, (release_values_fields release).2.2⟩
    · obtain ⟨h, _, _, nat, g⟩ := store_clear_restrict_arenas store levels envOK nodes univs inv clear
      exact ⟨h, nat, g, clear_verdict_known clear⟩
  exact ⟨post.2.2.1.trans gen, post.2.2.2.trans key,
    by rw [post.2.2.2, key, post.2.1]; exact old.holder known, Ghost.init, post.1, fun _ => rfl⟩

/-- On dispatch the jobs are the owner's former queue. Move an untouched or newly seeded
store to the worker fork and its batch environment, using the snapshot's actual cells. -/
theorem saved_store_of_dispatch {inp : parse.Input} {child : term.Terms} {pb : parse.PendingBatch} {s rows}
    (entry : StorePoolEntryOK inp rows s) (jobs : pb.jobs.val = inp.jobs.val)
    (decls : pb.env.decls = inp.env.decls)
    (names : ∀ i, arenaCell pb.env.names i = arenaCell inp.env.names i)
    (keys : ∀ i, arenaCell pb.env.name_keys i = arenaCell inp.env.name_keys i)
    (envAt : ∀ ctx rs, EnvOK inp.t inp.env ctx rs → EnvOK inp.t pb.env ctx rs)
    (levels : LevelArenaWF inp.t.u.levels) (levels' : LevelArenaWF child.u.levels)
    (nodes : ∀ i, arenaCell child.scope.nodes i = arenaCell inp.t.scope.nodes i)
    (univs : ∀ i, arenaCell child.u.levels i = arenaCell inp.t.u.levels i) :
    SavedStore child pb s := by
  have hn := arenaExtends_of_cells nodes
  have hl := arenaExtends_of_cells univs
  have receipt := entry.holder.grow hn hl (IndexExtends.of_extends (arenaExtends_of_cells keys))
    (IndexExtends.of_extends (arenaExtends_of_cells names))
    (show RowsKept inp.env pb.env from fun _ d hd => ⟨d, by rw [decls]; exact hd, RowKept.refl d⟩)
  rcases entry with ⟨_, _, values⟩ | ⟨tag, gen, dead, _, _, _, reads⟩
  · exact saved_store_of_fresh receipt values
  refine ⟨receipt, fun job member retained => ?_⟩
  rcases retained with fresh | matched
  · rw [gen] at fresh; cases fresh
  obtain ⟨eq, jr, G, _, _, env, inv, empty⟩ := reads _ _ (.queued (jobs ▸ member))
    (Option.some.inj (gen.symm.trans matched))
  have env' := (envAt _ jr env).grow hn levels.mem levels'.mem hl
  have same := staticWorld_congr_env_cells (kn := job.context.known) (eq ▸ dead) env env' nodes univs names keys
  exact ⟨G, s.native, same ▸ storeInv_of_rows_extend inv env env' (fun _ _ h => h), empty⟩

/-- A waited dispatch starts on its actual private fork with a store valid in the saved
batch. Dispatch may pop a pooled store or seed a fresh one with the owner's base receipts. -/
theorem submitted_worker_start
    (pool : ∀ {T F : Type} (inst : core.ops.function.FnOnce F Unit (T × Bool)) (f : F)
      (h : parse.checkers.Handle T) (r : T), parse.checkers.run inst f = Result.ok (.Ok h) →
      h.wait = Result.ok (.Ok r) → ∃ b, inst.call_once f () = Result.ok (r, b))
    (arc : ArcGetMutLaw) {inp out : parse.Input} {budget rows pb} {d : parse.Dispatched} {result}
    (store : StoreOK inp.t.u.levels inp.t.scope) (levels : LevelArenaWF inp.t.u.levels) (inst : InstOK inp.t)
    (tables : FlushNameTablesOK inp.env) (entries : ∀ s ∈ inp.stores.val, StorePoolEntryOK inp rows s)
    (holder : HolderOK inp.t inp.env inp.base_verdicts.1 inp.base_verdicts.2)
    (submit : inp.submit_jobs budget = Result.ok (.Ok (), out)) (batch : out.pending_batch = some pb)
    (member : d ∈ out.pending.val) (waited : d.handle.wait = Result.ok (.Ok result)) :
    ∃ (R : Type) (rangesInst : parse.Ranges R) (t : term.Terms) (s : nbe.Store) (ranges : R) (okFlag : Bool),
      SavedStore t pb s ∧ StoreOK t.u.levels t.scope ∧ LevelArenaWF t.u.levels ∧ InstOK t ∧
      t.scope.nodes.private = true ∧ t.scope.«meta».private = true ∧ t.u.levels.private = true ∧
      t.scope.nodes.tail.val = [] ∧ t.scope.«meta».tail.val = [] ∧ t.u.levels.tail.val = [] ∧
      (∀ k, arenaCell t.scope.nodes k = arenaCell inp.t.scope.nodes k) ∧
      (∀ k, arenaCell t.scope.«meta» k = arenaCell inp.t.scope.«meta» k) ∧
      (∀ k, arenaCell t.u.levels k = arenaCell inp.t.u.levels k) ∧
      parse.worker_entry rangesInst t pb.env s pb.jobs.slice pb.order.slice ranges pb.store_budget =
        Result.ok (result, okFlag) := by
  obtain ⟨actual, base, installed, _, jobs, decls, _, names, keys, envAt,
    _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, nodeBase, metaBase, levelBase, _,
    _, _, _, _, _, _, _, worker⟩ :=
    submit_jobs_ok pool (fun x o back h => arc x o back h) (StorePoolEntryOK inp rows)
      (fun _ _ clone seed => .inl (seed_pool_with_holder holder clone seed)) entries store levels inst tables submit
  cases Option.some.inj (installed.symm.trans batch)
  obtain ⟨R, ri, t, s, ranges, flag, entry, hs, hl, hi, pn, pm, pl, tn, tm, tl, _, _, _,
    nodeFork, metaFork, levelFork, run⟩ := worker d member result waited
  have nodes := fun k => (nodeFork k).trans (nodeBase k)
  have univs := fun k => (levelFork k).trans (levelBase k)
  exact ⟨R, ri, t, s, ranges, flag, saved_store_of_dispatch entry jobs decls names keys
    (envAt inp.t) levels hl nodes univs, hs, hl, hi, pn, pm, pl, tn, tm, tl, nodes,
    fun k => (metaFork k).trans (metaBase k), univs, run⟩

/-- At detachment the stored receipt comes from the batch snapshot. Eligibility supplies the class-bearing store only on a matching generation. -/
theorem saved_store_of_batch {H Q inp b mid rows s} (reach : Layered.Session.BatchReach H Q inp b mid)
    (member : s ∈ inp.stores.val) (entry : StorePoolEntryOK inp rows s)
    (postNodes : InMemoryArenaWF b.post.t.scope.nodes) (postLevels : InMemoryArenaWF b.post.t.u.levels)
    (nodes : InMemoryArenaWF inp.t.scope.nodes) (levels : InMemoryArenaWF inp.t.u.levels) :
    SavedStore inp.t b.pb s := by
  obtain ⟨prefixN, _, prefixL⟩ := reach.terms
  refine ⟨(reach.poolAtBatch s member).grow (extends_of_prefix postNodes nodes prefixN)
    (extends_of_prefix postLevels levels prefixL) (.refl _) (.refl _) (fun _ d hd => ⟨d, hd, RowKept.refl d⟩), ?_⟩
  intro job hj retains
  rcases entry with ⟨_, _, fresh⟩ | ⟨tag, gen, _, _, _, _, readers⟩
  · obtain ⟨vs, inv⟩ := fresh _ _
    exact ⟨Ghost.init, vs, inv, fun _ => rfl⟩
  · rcases retains with noTag | same
    · rw [gen] at noTag; cases noTag
    · obtain ⟨_, _, G, _, _, _, inv, empty⟩ := readers _ _ (.batch reach.batch.2.1 hj)
          (Option.some.inj (gen.symm.trans same))
      exact ⟨G, s.native, inv, empty⟩

/-- Selection for a real member of the saved batch, after a physical freeze and fork. -/
theorem select_saved_batch {t frozen child remaining : term.Terms} {lease : term.TermsLease}
    {pb : parse.PendingBatch} {job : parse.Job} {rows : U32 → Option env.Decl} {s out : nbe.Store}
    (member : job ∈ pb.jobs.val) (saved : SavedStore t pb s)
    (arc : ArcGetMutLaw) (live : job.context.live = false)
    (wf : StoreOK t.u.levels t.scope) (levels : LevelArenaWF t.u.levels) (inst : InstOK t)
    (envOK : EnvOK t pb.env job.context rows) (known : KnownResolutions pb.env job.context job.context.known)
    (freeze : term.Terms.freeze t = Result.ok frozen)
    (fork : term.Terms.fork_leased frozen = Result.ok ((child, lease), remaining))
    (select : nbe.Store.for_context s job.context = Result.ok out) :
    ∃ G', StoreInv (staticWorld child pb.env job.context job.context.known) G' out pb.env ∧ ∀ lid, G'.locals out.context.val lid = none := by
  by_cases retains : s.generation = none ∨ s.generation = some job.context.generation
  · obtain ⟨G, vs, inv, empty⟩ := saved.2 job member retains
    obtain ⟨atFork, holder⟩ := reader_at_fork arc live wf levels inst envOK freeze fork inv saved.1
    exact select_in_reader known holder (G := G) (fun _ => ⟨vs, atFork⟩) (fun _ => empty) select
  · obtain ⟨wfF, levelsF, instF, nodesF, _, cellsF, _⟩ := terms_freeze_ok wf levels inst (fun x o back hx => arc x o back hx) freeze
    obtain ⟨_, _, _, _, _, _, nodesC, _, cellsC, _⟩ := terms_fork_leased_ok wfF levelsF instF fork
    have holder := saved.1.grow (arenaExtends_of_cells (fun k => (nodesC k).trans (nodesF k)))
      (arenaExtends_of_cells (fun k => (cellsC k).trans (cellsF k))) (.refl _) (.refl _)
      (fun _ d hd => ⟨d,hd,RowKept.refl d⟩)
    exact select_in_reader known holder (G := Ghost.init) (fun h => (retains h).elim) (fun _ _ => rfl) select

end Layered.Check
